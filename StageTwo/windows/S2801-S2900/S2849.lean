import Direct300.Schedule

namespace Direct300.S2849

def slice : Slice := ⟨10304931767, 10308380119, 33159172838, 33170817846, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215522 := by decide +kernel

def plan : Schedule 10304931767 10308380119 33159172838 33170817846 :=
  .leaf slice bounds.1

end Direct300.S2849
