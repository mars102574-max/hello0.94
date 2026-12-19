import Direct300.Schedule

namespace Direct300.S2492

def slice : Slice := ⟨9070225954, 9073695170, 29001904470, 29013549481, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 216826 := by decide +kernel

def plan : Schedule 9070225954 9073695170 29001904470 29013549481 :=
  .leaf slice bounds.1

end Direct300.S2492
