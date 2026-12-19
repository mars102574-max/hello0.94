import Direct300.Schedule

namespace Direct300.S2943

def slice : Slice := ⟨10628841979, 10632285309, 34253803724, 34265448731, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 215209 := by decide +kernel

def plan : Schedule 10628841979 10632285309 34253803724 34265448731 :=
  .leaf slice bounds.1

end Direct300.S2943
