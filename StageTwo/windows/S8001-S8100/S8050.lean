import Direct300.Schedule

namespace Direct300.S8050

def slice : Slice := ⟨27764717989, 27768012166, 93720967050, 93732610999, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205887 := by decide +kernel

def plan : Schedule 27764717989 27768012166 93720967050 93732610999 :=
  .leaf slice bounds.1

end Direct300.S8050
