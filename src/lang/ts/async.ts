// Array and tree traversal with async callbacks. Each helper runs its callbacks one after the other, in order,
// so that state which a callback reads or writes changes in the same order as in a synchronous loop.
import type * as ast from "tsrs/ast"

type Items<T> = readonly T[]
type Callback<T, R> = (item: T, index: number, items: Items<T>) => R | Promise<R>

export const mapAsync = async <T, R>(items: Items<T>, callback: Callback<T, R>): Promise<R[]> => {
  const out: R[] = []
  for (const [index, item] of items.entries()) out.push(await callback(item, index, items))
  return out
}

export const flatMapAsync = async <T, R>(items: Items<T>, callback: Callback<T, R | readonly R[]>): Promise<R[]> => (await mapAsync(items, callback)).flat() as R[]

export const forEachAsync = async <T>(items: Iterable<T>, callback: (item: T, index: number) => unknown): Promise<void> => {
  let index = 0
  for (const item of items) await callback(item, index++)
}

export const filterAsync = async <T>(items: Items<T>, callback: Callback<T, unknown>): Promise<T[]> => {
  const out: T[] = []
  for (const [index, item] of items.entries()) if (await callback(item, index, items)) out.push(item)
  return out
}

export const findIndexAsync = async <T>(items: Items<T>, callback: Callback<T, unknown>): Promise<number> => {
  for (const [index, item] of items.entries()) if (await callback(item, index, items)) return index
  return -1
}

export const findAsync = async <T>(items: Items<T>, callback: Callback<T, unknown>): Promise<T | undefined> => {
  const index = await findIndexAsync(items, callback)
  return index < 0 ? undefined : items[index]
}

export const someAsync = async <T>(items: Items<T>, callback: Callback<T, unknown>): Promise<boolean> => (await findIndexAsync(items, callback)) >= 0

export const everyAsync = async <T>(items: Items<T>, callback: Callback<T, unknown>): Promise<boolean> =>
  (await findIndexAsync(items, async (item, index, all) => !(await callback(item, index, all)))) < 0

export const reduceAsync = async <T, R>(items: Items<T>, callback: (state: R, item: T, index: number) => R | Promise<R>, initial: R): Promise<R> => {
  let state = initial
  for (const [index, item] of items.entries()) state = await callback(state, item, index)
  return state
}

/** Visits the direct children in order and stops at the first truthy result, as `forEachChild` does. */
export const forEachChildAsync = async <T>(node: ast.Node, callback: (child: ast.Node) => T | Promise<T>): Promise<T | undefined> => {
  const children: ast.Node[] = []
  node.forEachChild((child) => void children.push(child))
  for (const child of children) {
    const result = await callback(child)
    if (result) return result
  }
  return undefined
}
