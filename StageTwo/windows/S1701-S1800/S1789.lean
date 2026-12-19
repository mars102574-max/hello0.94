import Direct300.Schedule

namespace Direct300.S1789

def slice : Slice := ⟨6613920839, 6617442781, 20815462843, 20827107852, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 220122 := by decide +kernel

def plan : Schedule 6613920839 6617442781 20815462843 20827107852 :=
  .leaf slice bounds.1

end Direct300.S1789
