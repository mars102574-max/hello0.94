import Direct300.Schedule

namespace Direct300.S0255

def slice : Slice := ⟨1037742638, 1041614042, 2960103152, 2971763417, 11660265⟩

theorem bounds : slice.Valid ∧ slice.pages = 241963 := by decide +kernel

def plan : Schedule 1037742638 1041614042 2960103152 2971763417 :=
  .leaf slice bounds.1

end Direct300.S0255
