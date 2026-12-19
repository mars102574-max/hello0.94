import Direct300.Schedule

namespace Direct300.S8174

def slice : Slice := ⟨28173062531, 28176354545, 95164816776, 95176460727, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205751 := by decide +kernel

def plan : Schedule 28173062531 28176354545 95164816776 95176460727 :=
  .leaf slice bounds.1

end Direct300.S8174
