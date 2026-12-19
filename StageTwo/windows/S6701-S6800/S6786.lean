import Direct300.Schedule

namespace Direct300.S6786

def slice : Slice := ⟨23585938058, 23589256607, 79003015000, 79014658951, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207410 := by decide +kernel

def plan : Schedule 23585938058 23589256607 79003015000 79014658951 :=
  .leaf slice bounds.1

end Direct300.S6786
