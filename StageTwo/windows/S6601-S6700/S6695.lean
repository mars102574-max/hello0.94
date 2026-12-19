import Direct300.Schedule

namespace Direct300.S6695

def slice : Slice := ⟨23283861030, 23287181520, 77943415607, 77955059555, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207531 := by decide +kernel

def plan : Schedule 23283861030 23287181520 77943415607 77955059555 :=
  .leaf slice bounds.1

end Direct300.S6695
