import Direct300.Schedule

namespace Direct300.S2716

def slice : Slice := ⟨9845807955, 9849263728, 31610386584, 31622031591, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 215986 := by decide +kernel

def plan : Schedule 9845807955 9849263728 31610386584 31622031591 :=
  .leaf slice bounds.1

end Direct300.S2716
