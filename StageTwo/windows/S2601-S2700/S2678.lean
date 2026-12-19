import Direct300.Schedule

namespace Direct300.S2678

def slice : Slice := ⟨9714445885, 9717903852, 31167876224, 31179521232, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 216123 := by decide +kernel

def plan : Schedule 9714445885 9717903852 31167876224 31179521232 :=
  .leaf slice bounds.1

end Direct300.S2678
