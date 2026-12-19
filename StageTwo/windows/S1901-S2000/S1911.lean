import Direct300.Schedule

namespace Direct300.S1911

def slice : Slice := ⟨7042947496, 7046458818, 22236153992, 22247799001, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 219458 := by decide +kernel

def plan : Schedule 7042947496 7046458818 22236153992 22247799001 :=
  .leaf slice bounds.1

end Direct300.S1911
