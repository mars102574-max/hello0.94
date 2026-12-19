import Direct300.Schedule

namespace Direct300.S9042

def slice : Slice := ⟨31024254330, 31027532126, 105271764860, 105283408810, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204863 := by decide +kernel

def plan : Schedule 31024254330 31027532126 105271764860 105283408810 :=
  .leaf slice bounds.1

end Direct300.S9042
