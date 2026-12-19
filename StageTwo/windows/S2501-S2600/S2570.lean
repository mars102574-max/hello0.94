import Direct300.Schedule

namespace Direct300.S2570

def slice : Slice := ⟨9340637944, 9344102334, 29910215207, 29921860214, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 216525 := by decide +kernel

def plan : Schedule 9340637944 9344102334 29910215207 29921860214 :=
  .leaf slice bounds.1

end Direct300.S2570
