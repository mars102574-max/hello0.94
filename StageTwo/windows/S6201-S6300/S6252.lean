import Direct300.Schedule

namespace Direct300.S6252

def slice : Slice := ⟨21810717971, 21814048339, 72785146020, 72796789967, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208148 := by decide +kernel

def plan : Schedule 21810717971 21814048339 72785146020 72796789967 :=
  .leaf slice bounds.1

end Direct300.S6252
