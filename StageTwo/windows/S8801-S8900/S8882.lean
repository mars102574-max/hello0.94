import Direct300.Schedule

namespace Direct300.S8882

def slice : Slice := ⟨30499605893, 30502886195, 103408732956, 103420376906, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205019 := by decide +kernel

def plan : Schedule 30499605893 30502886195 103408732956 103420376906 :=
  .leaf slice bounds.1

end Direct300.S8882
