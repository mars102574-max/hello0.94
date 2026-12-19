import Direct300.Schedule

namespace Direct300.S8339

def slice : Slice := ⟨28716012251, 28719301440, 97086068428, 97097712379, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205575 := by decide +kernel

def plan : Schedule 28716012251 28719301440 97086068428 97097712379 :=
  .leaf slice bounds.1

end Direct300.S8339
