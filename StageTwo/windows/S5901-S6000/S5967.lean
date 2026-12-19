import Direct300.Schedule

namespace Direct300.S5967

def slice : Slice := ⟨20860603623, 20863940756, 69466620440, 69478264385, 11643945⟩

theorem bounds : slice.Valid ∧ slice.pages = 208571 := by decide +kernel

def plan : Schedule 20860603623 20863940756 69466620440 69478264385 :=
  .leaf slice bounds.1

end Direct300.S5967
