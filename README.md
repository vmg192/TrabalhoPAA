# Link para o vídeo da apresentação:

https://photos.app.goo.gl/FDeNfSzVTcYaFrz17

# Formalização do Mergesort em Rocq

Este repositório contém o projeto final da disciplina de **Projeto e Análise de Algoritmos**. O objetivo do trabalho é provar matematicamente a corretude do algoritmo de ordenação **Mergesort**, garantindo que sua saída sempre estará ordenada e será uma permutação exata da lista de entrada.

A demonstração matemática foi 100% verificada no assistente de provas **Rocq** (anteriormente conhecido como Coq), sem a utilização de quaisquer lemas admitidos (`Admitted`).

## 🛠️ Requisitos

Para compilar o código fonte e verificar as provas, você precisará do compilador do Rocq. A versão utilizada neste trabalho foi a **9.1.1** (lembrando que as provas de medida foram atualizadas para a nova padronização de bibliotecas da versão 9, utilizando `skipn_length` ao invés do antigo `length_skipn`).

Caso utilize o gerenciador de pacotes `opam`, você pode configurar o ambiente rodando:
```bash
eval $(opam env --switch=coq-9)
```

## 🚀 Como Compilar as Provas

A compilação do projeto é inteiramente gerenciada pelo `Makefile` incluso na raiz. Para executar o compilador do Rocq e validar todas as provas presentes em `src/merge_sort.v`, basta rodar:

```bash
make
```
*(ou `make coq`)*. 
Este comando irá gerar dinamicamente o `_CoqProject` e compilar os binários matemáticos (`.vo`, `.glob`).

Para limpar o repositório e apagar os arquivos binários temporários compilados, utilize:
```bash
make clean
```

## 📄 Gerando a Documentação (PDF)

O projeto também acompanha regras para gerar automaticamente o código Coq formatado em blocos LaTeX, graças à ferramenta `coqdoc`.

Se você tiver uma distribuição LaTeX local instalada (com o utilitário `pdflatex`), você pode compilar o relatório completo em PDF rodando:

```bash
make doc
```

Isso irá compilar o arquivo na pasta `latex/` e gerar o relatório final `relatorio.pdf`.

## 📁 Estrutura do Repositório

- **`Makefile`**: Script principal de compilação.
- **`src/`**: Contém o código-fonte principal e as demonstrações do trabalho (`merge_sort.v`).
- **`latex/`**: Arquivos fonte do relatório técnico em PDF (formatados para importar o código gerado via `coqdoc`).
- **PDF da Apresentação**: Slides detalhando o passo-a-passo e os desafios da formalização matemática.
