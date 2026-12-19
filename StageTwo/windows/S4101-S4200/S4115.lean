import Direct300.Schedule

namespace Direct300.S4115

def slice : Slice := ⟨14632734921, 14636127222, 47901754774, 47913399782, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212019 := by decide +kernel

def plan : Schedule 14632734921 14636127222 47901754774 47913399782 :=
  .leaf slice bounds.1

end Direct300.S4115
