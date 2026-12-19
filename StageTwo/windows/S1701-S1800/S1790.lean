import Direct300.Schedule

namespace Direct300.S1790

def slice : Slice := ⟨6617442781, 6620964633, 20827107852, 20838752863, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 220116 := by decide +kernel

def plan : Schedule 6617442781 6620964633 20827107852 20838752863 :=
  .leaf slice bounds.1

end Direct300.S1790
