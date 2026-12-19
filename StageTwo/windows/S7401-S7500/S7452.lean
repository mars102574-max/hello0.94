import Direct300.Schedule

namespace Direct300.S7452

def slice : Slice := ⟨25791560114, 25794865261, 86757885306, 86769529254, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206572 := by decide +kernel

def plan : Schedule 25791560114 25794865261 86757885306 86769529254 :=
  .leaf slice bounds.1

end Direct300.S7452
