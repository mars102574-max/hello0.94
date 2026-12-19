import Direct300.Schedule

namespace Direct300.S0239

def slice : Slice := ⟨975694025, 979578058, 2773538890, 2785199157, 11660267⟩

theorem bounds : slice.Valid ∧ slice.pages = 242753 := by decide +kernel

def plan : Schedule 975694025 979578058 2773538890 2785199157 :=
  .leaf slice bounds.1

end Direct300.S0239
