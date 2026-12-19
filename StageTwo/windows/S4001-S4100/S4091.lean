import Direct300.Schedule

namespace Direct300.S4091

def slice : Slice := ⟨14551308729, 14554701908, 47622274547, 47633919556, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212074 := by decide +kernel

def plan : Schedule 14551308729 14554701908 47622274547 47633919556 :=
  .leaf slice bounds.1

end Direct300.S4091
