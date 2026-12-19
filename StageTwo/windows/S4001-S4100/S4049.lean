import Direct300.Schedule

namespace Direct300.S4049

def slice : Slice := ⟨14408761952, 14412156681, 47133184150, 47144829161, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212171 := by decide +kernel

def plan : Schedule 14408761952 14412156681 47133184150 47144829161 :=
  .leaf slice bounds.1

end Direct300.S4049
