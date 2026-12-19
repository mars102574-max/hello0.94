import Direct300.Schedule

namespace Direct300.S4116

def slice : Slice := ⟨14636127222, 14639519487, 47913399782, 47925044792, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212017 := by decide +kernel

def plan : Schedule 14636127222 14639519487 47913399782 47925044792 :=
  .leaf slice bounds.1

end Direct300.S4116
