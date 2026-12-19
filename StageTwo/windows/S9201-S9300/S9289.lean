import Direct300.Schedule

namespace Direct300.S9289

def slice : Slice := ⟨31833403101, 31836677121, 108147820363, 108159464316, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 204627 := by decide +kernel

def plan : Schedule 31833403101 31836677121 108147820363 108159464316 :=
  .leaf slice bounds.1

end Direct300.S9289
