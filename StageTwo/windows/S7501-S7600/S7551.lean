import Direct300.Schedule

namespace Direct300.S7551

def slice : Slice := ⟨26118677337, 26121980603, 87910636299, 87922280245, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 206455 := by decide +kernel

def plan : Schedule 26118677337 26121980603 87910636299 87922280245 :=
  .leaf slice bounds.1

end Direct300.S7551
