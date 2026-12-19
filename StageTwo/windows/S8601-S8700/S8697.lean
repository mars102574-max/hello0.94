import Direct300.Schedule

namespace Direct300.S8697

def slice : Slice := ⟨29892475774, 29895759036, 101254602317, 101266246267, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205204 := by decide +kernel

def plan : Schedule 29892475774 29895759036 101254602317 101266246267 :=
  .leaf slice bounds.1

end Direct300.S8697
