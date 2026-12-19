import Direct300.Schedule

namespace Direct300.S1657

def slice : Slice := ⟨6148210087, 6151744447, 19278321598, 19289966606, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 220898 := by decide +kernel

def plan : Schedule 6148210087 6151744447 19278321598 19289966606 :=
  .leaf slice bounds.1

end Direct300.S1657
