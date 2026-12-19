import Direct300.Schedule

namespace Direct300.S1387

def slice : Slice := ⟨5190109990, 5193673501, 16134169054, 16145814062, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 222720 := by decide +kernel

def plan : Schedule 5190109990 5193673501 16134169054 16145814062 :=
  .leaf slice bounds.1

end Direct300.S1387
