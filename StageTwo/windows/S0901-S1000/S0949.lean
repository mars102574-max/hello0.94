import Direct300.Schedule

namespace Direct300.S0949

def slice : Slice := ⟨3617245041, 3620868245, 11036849676, 11048481647, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 226451 := by decide +kernel

def plan : Schedule 3617245041 3620868245 11036849676 11048481647 :=
  .leaf slice bounds.1

end Direct300.S0949
