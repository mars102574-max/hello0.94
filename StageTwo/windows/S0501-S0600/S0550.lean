import Direct300.Schedule

namespace Direct300.S0550

def slice : Slice := ⟨2154375541, 2158094211, 6395693798, 6407325768, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 232417 := by decide +kernel

def plan : Schedule 2154375541 2158094211 6395693798 6407325768 :=
  .leaf slice bounds.1

end Direct300.S0550
