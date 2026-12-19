import Direct300.Schedule

namespace Direct300.S0349

def slice : Slice := ⟨1398702015, 1402513402, 4056168183, 4067828447, 11660264⟩

theorem bounds : slice.Valid ∧ slice.pages = 238212 := by decide +kernel

def plan : Schedule 1398702015 1402513402 4056168183 4067828447 :=
  .leaf slice bounds.1

end Direct300.S0349
