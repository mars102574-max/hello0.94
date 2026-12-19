import Direct300.Schedule

namespace Direct300.S2717

def slice : Slice := ⟨9849263728, 9852719445, 31622031591, 31633676602, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215983 := by decide +kernel

def plan : Schedule 9849263728 9852719445 31622031591 31633676602 :=
  .leaf slice bounds.1

end Direct300.S2717
