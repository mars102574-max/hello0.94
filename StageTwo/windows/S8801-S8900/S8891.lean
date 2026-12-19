import Direct300.Schedule

namespace Direct300.S8891

def slice : Slice := ⟨30529128043, 30532408203, 103513528500, 103525172450, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205010 := by decide +kernel

def plan : Schedule 30529128043 30532408203 103513528500 103525172450 :=
  .leaf slice bounds.1

end Direct300.S8891
