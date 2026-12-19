import Direct300.Schedule

namespace Direct300.S8859

def slice : Slice := ⟨30424154573, 30427435240, 103140922119, 103152566070, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205042 := by decide +kernel

def plan : Schedule 30424154573 30427435240 103140922119 103152566070 :=
  .leaf slice bounds.1

end Direct300.S8859
