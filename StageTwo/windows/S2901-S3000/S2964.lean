import Direct300.Schedule

namespace Direct300.S2964

def slice : Slice := ⟨10701140927, 10704583159, 34498348922, 34509993930, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215140 := by decide +kernel

def plan : Schedule 10701140927 10704583159 34498348922 34509993930 :=
  .leaf slice bounds.1

end Direct300.S2964
