import Direct300.Schedule

namespace Direct300.S8703

def slice : Slice := ⟨29912175103, 29915458267, 101324466014, 101336109960, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 205198 := by decide +kernel

def plan : Schedule 29912175103 29915458267 101324466014 101336109960 :=
  .leaf slice bounds.1

end Direct300.S8703
