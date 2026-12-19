import Direct300.Schedule

namespace Direct300.S1319

def slice : Slice := ⟨4947506599, 4951078435, 15342308412, 15353953421, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 223240 := by decide +kernel

def plan : Schedule 4947506599 4951078435 15342308412 15353953421 :=
  .leaf slice bounds.1

end Direct300.S1319
