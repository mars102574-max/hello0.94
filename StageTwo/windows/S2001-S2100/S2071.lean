import Direct300.Schedule

namespace Direct300.S2071

def slice : Slice := ⟨7603721711, 7607220174, 24099355501, 24111000510, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218654 := by decide +kernel

def plan : Schedule 7603721711 7607220174 24099355501 24111000510 :=
  .leaf slice bounds.1

end Direct300.S2071
