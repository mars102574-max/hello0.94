import Direct300.Schedule

namespace Direct300.S0336

def slice : Slice := ⟨1349104167, 1352922716, 3904584721, 3916244986, 11660265⟩

theorem bounds : slice.Valid ∧ slice.pages = 238660 := by decide +kernel

def plan : Schedule 1349104167 1352922716 3904584721 3916244986 :=
  .leaf slice bounds.1

end Direct300.S0336
