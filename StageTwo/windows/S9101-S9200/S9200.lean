import Direct300.Schedule

namespace Direct300.S9200

def slice : Slice := ⟨31541954827, 31545230194, 107111508868, 107123152816, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204711 := by decide +kernel

def plan : Schedule 31541954827 31545230194 107111508868 107123152816 :=
  .leaf slice bounds.1

end Direct300.S9200
