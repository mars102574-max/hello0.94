import Direct300.Schedule

namespace Direct300.S5820

def slice : Slice := ⟨20369777671, 20373118433, 67754959876, 67766603824, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208798 := by decide +kernel

def plan : Schedule 20369777671 20373118433 67754959876 67766603824 :=
  .leaf slice bounds.1

end Direct300.S5820
