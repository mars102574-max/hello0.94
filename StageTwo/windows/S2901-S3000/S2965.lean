import Direct300.Schedule

namespace Direct300.S2965

def slice : Slice := ⟨10704583159, 10708025340, 34509993930, 34521638941, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215137 := by decide +kernel

def plan : Schedule 10704583159 10708025340 34509993930 34521638941 :=
  .leaf slice bounds.1

end Direct300.S2965
