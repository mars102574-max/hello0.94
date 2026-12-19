import Direct300.Schedule

namespace Direct300.S2326

def slice : Slice := ⟨8493442412, 8496922466, 27068832908, 27080477916, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 217504 := by decide +kernel

def plan : Schedule 8493442412 8496922466 27068832908 27080477916 :=
  .leaf slice bounds.1

end Direct300.S2326
