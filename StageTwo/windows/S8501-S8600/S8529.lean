import Direct300.Schedule

namespace Direct300.S8529

def slice : Slice := ⟨29340656412, 29343942421, 99298418816, 99310062764, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205376 := by decide +kernel

def plan : Schedule 29340656412 29343942421 99298418816 99310062764 :=
  .leaf slice bounds.1

end Direct300.S8529
