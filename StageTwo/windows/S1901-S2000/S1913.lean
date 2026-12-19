import Direct300.Schedule

namespace Direct300.S1913

def slice : Slice := ⟨7049970056, 7053481211, 22259444010, 22271089022, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 219448 := by decide +kernel

def plan : Schedule 7049970056 7053481211 22259444010 22271089022 :=
  .leaf slice bounds.1

end Direct300.S1913
