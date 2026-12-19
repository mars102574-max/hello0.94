import Direct300.Schedule

namespace Direct300.S8726

def slice : Slice := ⟨29987683808, 29990966601, 101592276850, 101603920798, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205175 := by decide +kernel

def plan : Schedule 29987683808 29990966601 101592276850 101603920798 :=
  .leaf slice bounds.1

end Direct300.S8726
