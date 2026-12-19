import Direct300.Schedule

namespace Direct300.S2850

def slice : Slice := ⟨10308380119, 10311828417, 33170817846, 33182462857, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215519 := by decide +kernel

def plan : Schedule 10308380119 10311828417 33170817846 33182462857 :=
  .leaf slice bounds.1

end Direct300.S2850
