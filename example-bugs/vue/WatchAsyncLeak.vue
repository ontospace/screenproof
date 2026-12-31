<script setup lang="ts">
import { computed, onMounted, reactive, ref, watch, watchEffect } from "vue"

interface UserState {
  name: string
  role: string
}

const state = reactive<UserState>({ name: "Ada", role: "admin" })
const { name } = state

const userId = ref(1)
const profile = ref<string>("loading")
const viewCount = ref(0)

const title = computed(() => {
  viewCount.value += 1
  return `${name} (${userId.value})`
})

watchEffect(async () => {
  const id = userId.value
  const res = await fetch(`/api/users/${id}`)
  const text = await res.text()
  profile.value = `${text}:${userId.value}`
})

const sourceA = ref(0)
const sourceB = ref(0)
watch(sourceA, () => {
  sourceB.value = sourceA.value + 1
})
watch(sourceB, () => {
  sourceA.value = sourceB.value + 1
})

await Promise.resolve()
onMounted(() => {})
</script>

<template>
  <h1>{{ title }}</h1>
  <p>{{ profile }}</p>
</template>
