import Direct300.Schedule

namespace Direct300.S1656

def slice : Slice := ⟨6144675628, 6148210087, 19266676587, 19278321598, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 220904 := by decide +kernel

def plan : Schedule 6144675628 6148210087 19266676587 19278321598 :=
  .leaf slice bounds.1

end Direct300.S1656
