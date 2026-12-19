import Direct300.Schedule

namespace Direct300.S4395

def slice : Slice := ⟨15581181698, 15584563844, 51162331971, 51173975921, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 211385 := by decide +kernel

def plan : Schedule 15581181698 15584563844 51162331971 51173975921 :=
  .leaf slice bounds.1

end Direct300.S4395
