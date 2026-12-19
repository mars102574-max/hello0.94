import Direct300.Schedule

namespace Direct300.S7300

def slice : Slice := ⟨25288953558, 25292261646, 84988004996, 84999648945, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206756 := by decide +kernel

def plan : Schedule 25288953558 25292261646 84988004996 84999648945 :=
  .leaf slice bounds.1

end Direct300.S7300
