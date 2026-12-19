import Direct300.Schedule

namespace Direct300.S1450

def slice : Slice := ⟨5414382292, 5417938479, 16867804645, 16879449654, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 222262 := by decide +kernel

def plan : Schedule 5414382292 5417938479 16867804645 16879449654 :=
  .leaf slice bounds.1

end Direct300.S1450
