import Direct300.Schedule

namespace Direct300.S1912

def slice : Slice := ⟨7046458818, 7049970056, 22247799001, 22259444010, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 219453 := by decide +kernel

def plan : Schedule 7046458818 7049970056 22247799001 22259444010 :=
  .leaf slice bounds.1

end Direct300.S1912
