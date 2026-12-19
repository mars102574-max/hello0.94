import Direct300.Schedule

namespace Direct300.S2072

def slice : Slice := ⟨7607220174, 7610718560, 24111000510, 24122645519, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218650 := by decide +kernel

def plan : Schedule 7607220174 7610718560 24111000510 24122645519 :=
  .leaf slice bounds.1

end Direct300.S2072
