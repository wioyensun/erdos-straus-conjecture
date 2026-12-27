$ErrorActionPreference = "Stop"
Push-Location $PSScriptRoot
try {
    pdflatex -interaction=nonstopmode erdos_straus_preprint.tex
    bibtex erdos_straus_preprint
    pdflatex -interaction=nonstopmode erdos_straus_preprint.tex
    pdflatex -interaction=nonstopmode erdos_straus_preprint.tex
    Write-Output "Built erdos_straus_preprint.pdf successfully."
} finally {
    Pop-Location
}
