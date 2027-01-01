<script setup lang="ts">
import { defineStore, storeToRefs } from "pinia"
import { reactive, ref, watch } from "vue"

interface CheckoutDraft {
  coupon: string
  region: string
}

const useCartStore = defineStore("cart", () => {
  const items = ref<string[]>(["book"])
  const discountCode = ref("SAVE10")
  return { items, discountCode }
})

const cart = useCartStore()
// BUG 1: Destructuring a Pinia store without storeToRefs() drops reactivity tracking.
const { items, discountCode } = cart

const draft = reactive<CheckoutDraft>({ coupon: "", region: "US" })
// BUG 2: Destructuring a reactive() object without toRefs() snapshots values at setup time.
const { coupon } = draft

const subtotal = ref(100)
const tax = ref(8)

// BUG 3: Two watchers mutate each other's tracked source without a converging guard.
watch(subtotal, (next) => {
  tax.value = next >= 100 ? 8 : 0
})

watch(
  tax,
  (next) => {
    subtotal.value = 100 - next
  },
  { immediate: true }
)

const applyPromo = () => {
  void storeToRefs(cart)
  subtotal.value += 10
}
</script>

<template>
  <section>
    <h2>{{ coupon || discountCode }}</h2>
    <p>{{ items.length }} items — subtotal {{ subtotal }} / tax {{ tax }}</p>
    <button @click="applyPromo">Add promo</button>
  </section>
</template>
