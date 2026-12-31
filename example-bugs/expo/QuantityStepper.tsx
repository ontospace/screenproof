import { useState } from "react"
import { Pressable, Text, View } from "react-native"

/**
 * Expo / React Native batched state loss: rapid stepper action calls setQuantity
 * twice from the same render snapshot, dropping one increment per tap.
 */
export const QuantityStepper = () => {
  const [quantity, setQuantity] = useState(1)

  const addPair = (): void => {
    setQuantity(quantity + 1)
    setQuantity(quantity + 1)
  }

  return (
    <View>
      <Pressable onPress={addPair}>
        <Text>Add 2 ({quantity})</Text>
      </Pressable>
    </View>
  )
}
