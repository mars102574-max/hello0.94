import Direct300.Schedule

namespace Direct300.S0332

def slice : Slice := ⟨1333824317, 1337645131, 3857943654, 3869603920, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 238801 := by decide +kernel

def plan : Schedule 1333824317 1337645131 3857943654 3869603920 :=
  .leaf slice bounds.1

end Direct300.S0332
