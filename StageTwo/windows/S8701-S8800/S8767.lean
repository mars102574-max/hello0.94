import Direct300.Schedule

namespace Direct300.S8767

def slice : Slice := ⟨30122265141, 30125547275, 102069678773, 102081322723, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205134 := by decide +kernel

def plan : Schedule 30122265141 30125547275 102069678773 102081322723 :=
  .leaf slice bounds.1

end Direct300.S8767
