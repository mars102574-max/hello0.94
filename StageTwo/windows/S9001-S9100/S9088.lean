import Direct300.Schedule

namespace Direct300.S9088

def slice : Slice := ⟨31175016905, 31178293989, 105807386533, 105819030483, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204818 := by decide +kernel

def plan : Schedule 31175016905 31178293989 105807386533 105819030483 :=
  .leaf slice bounds.1

end Direct300.S9088
